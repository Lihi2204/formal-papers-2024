module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import PaperLib.Analysis.PDE.WeylChamber.DihedralConjecture
public import Papers.arxiv_2401_03957.Orthogonal

/-!
# Appendix (B): Wedge Chambers $H_m \subset \mathbb{R}^d$, Kernel Factorization, and Erratum 5

Formalizes the higher-dimensional wedge theory ($H_m \subset \mathbb{R}^d$, $d \ge 2$ and $d \ge 3$)
from Section 6 Appendix (B) of `arXiv:2401.03957v1`:

* The embedded dihedral root system `wedgeRootSystem d m`, inward facet normals
  `wedgeNormal1 d m`, `wedgeNormal2 d m` with inner product `-Real.cos (Real.pi / m)`, and the
  wedge chamber `wedgeChamber d m = {x | wedgeLastTwo hd x ∈ dihedralChamber m}`.
* Exact Euclidean distance identities `Metric.infDist x (wedgeFace1 d m)`,
  `Metric.infDist x (wedgeFace2 d m)`, and `Metric.infDist x (wedgeEdge d m) = ‖wedgeLastTwo hd x‖`,
  together with the product factorization of `weylEtaHeatKernel (wedgeRootSystem d m)`.
* Conditional `\eqref{hip222}` (`3 ≤ d`, `2 ≤ m`: `wedge_heatKernel_comparable_of_conjecture`)
  and Erratum 5 counterexamples (`main.tex:1696–1700`, `1726`).

## Source correspondence & errata

* `main.tex` (`arXiv:2401.03957v1`): Appendix (B) (`\label{hip222}`,
  L1690–1728); Erratum 5 (`main.tex:1696–1700`, `1726`).
-/

public section

namespace Papers.arxiv_2401_03957

open WeylChamber
open scoped InnerProductSpace RealInnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Wedge coordinates, root system, normals, and chamber -/

section WedgeGeometry

/-- Projection onto the first `d - 2` coordinates `x' ∈ ℝ^{d-2}` for `x ∈ ℝ^d` (`2 ≤ d`). -/
@[expose] noncomputable def wedgeHead {d : ℕ} (_hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d - 2)) :=
  WithLp.toLp 2 fun i : Fin (d - 2) ↦ x ⟨i.1, by omega⟩
@[simp, grind =] theorem wedgeHead_apply {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin (d - 2)) : wedgeHead hd x i = x ⟨i.1, by omega⟩ := rfl
@[simp] theorem wedgeHead_sub {d : ℕ} (hd : 2 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    wedgeHead hd (x - y) = wedgeHead hd x - wedgeHead hd y := rfl

/-- Projection onto the last two coordinates `x'' = (x_{d-2}, x_{d-1}) ∈ ℝ^2` (`2 ≤ d`). -/
@[expose] noncomputable def wedgeLastTwo {d : ℕ} (_hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : E₂ :=
  WithLp.toLp 2 ![x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩]
@[simp, grind =] theorem wedgeLastTwo_apply_zero {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : wedgeLastTwo hd x 0 = x ⟨d - 2, by omega⟩ := rfl
@[simp, grind =] theorem wedgeLastTwo_apply_one {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : wedgeLastTwo hd x 1 = x ⟨d - 1, by omega⟩ := rfl
@[simp] theorem wedgeLastTwo_zero {d : ℕ} (hd : 2 ≤ d) : wedgeLastTwo hd 0 = 0 := by
  ext i; fin_cases i <;> rfl
@[simp] theorem wedgeLastTwo_sub {d : ℕ} (hd : 2 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    wedgeLastTwo hd (x - y) = wedgeLastTwo hd x - wedgeLastTwo hd y := by
  ext i; fin_cases i <;> simp

private lemma fin_sum_split_two {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    ∑ i : Fin d, f i =
      (∑ i : Fin (d - 2), f ⟨i.1, by omega⟩) + f ⟨d - 2, by omega⟩ + f ⟨d - 1, by omega⟩ := by
  rw [← Equiv.sum_comp ((finSumFinEquiv (m := d - 2) (n := 2)).trans (finCongr (by omega))),
    Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]
  congr 1; congr 1; congr 1; ext; simp [finSumFinEquiv]; omega

private lemma euclidean_norm_sq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ^ 2 = ∑ i : Fin n, z i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]

private noncomputable def wedgeReplace {d : ℕ} (_hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (v : E₂) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if i.1 = d - 2 then v 0 else if i.1 = d - 1 then v 1 else x i
private lemma wedgeReplace_apply {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) (v : E₂)
    (i : Fin d) : wedgeReplace hd x v i =
      if i.1 = d - 2 then v 0 else if i.1 = d - 1 then v 1 else x i := rfl
private lemma wedgeHead_wedgeReplace {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (v : E₂) : wedgeHead hd (wedgeReplace hd x v) = wedgeHead hd x := by
  ext i; simp [wedgeReplace_apply, show i.1 ≠ d - 2 by omega, show i.1 ≠ d - 1 by omega]
private lemma wedgeLastTwo_wedgeReplace {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (v : E₂) : wedgeLastTwo hd (wedgeReplace hd x v) = v := by
  ext j; fin_cases j <;> simp [wedgeReplace_apply, show d - 1 ≠ d - 2 by omega]
private lemma wedgeReplace_self {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    wedgeReplace hd x (wedgeLastTwo hd x) = x := by
  ext i; rw [wedgeReplace_apply]; split_ifs with h1 h2
  exacts [congr_arg (x ·) (Fin.ext h1.symm), congr_arg (x ·) (Fin.ext h2.symm), rfl]
private lemma wedgeReplace_wedgeReplace {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (u v : E₂) : wedgeReplace hd (wedgeReplace hd x u) v = wedgeReplace hd x v := by
  ext i; simp only [wedgeReplace_apply]; split_ifs <;> rfl

/-- Isometric embedding `ℝ^2 →ₗᵢ[ℝ] ℝ^d` placing `(v₀, v₁)` into the last two coordinates
`d - 2` and `d - 1` (`2 ≤ d`). -/
@[expose] noncomputable def wedgeEmbed {d : ℕ} (hd : 2 ≤ d) :
    E₂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 fun i : Fin d ↦
    if i.1 = d - 2 then v 0 else if i.1 = d - 1 then v 1 else 0
  map_add' u v := by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [euclidean_norm_sq, euclidean_norm_sq, fin_sum_split_two hd, Fin.sum_univ_two]
    simp [show ∀ i : Fin (d - 2), i.1 ≠ d - 2 ∧ i.1 ≠ d - 1 by intro i; omega,
      show d - 1 ≠ d - 2 by omega]
@[simp, grind =] theorem wedgeEmbed_apply {d : ℕ} (hd : 2 ≤ d) (v : E₂) (i : Fin d) :
    wedgeEmbed hd v i = if i.1 = d - 2 then v 0 else if i.1 = d - 1 then v 1 else 0 := rfl
@[simp] theorem wedgeHead_wedgeEmbed {d : ℕ} (hd : 2 ≤ d) (v : E₂) :
    wedgeHead hd (wedgeEmbed hd v) = 0 := by
  ext i; simp [show i.1 ≠ d - 2 by omega, show i.1 ≠ d - 1 by omega]
@[simp] theorem wedgeLastTwo_wedgeEmbed {d : ℕ} (hd : 2 ≤ d) (v : E₂) :
    wedgeLastTwo hd (wedgeEmbed hd v) = v := by
  ext j; fin_cases j <;> simp [show d - 1 ≠ d - 2 by omega]
@[simp] theorem inner_wedgeEmbed_right {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (v : E₂) :
    ⟪x, wedgeEmbed hd v⟫_ℝ = ⟪wedgeLastTwo hd x, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, fin_sum_split_two hd, Fin.sum_univ_two]
  have h0 : (∑ i : Fin (d - 2), ⟪x ⟨i.1, by omega⟩, wedgeEmbed hd v ⟨i.1, by omega⟩⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp [show i.1 ≠ d - 2 by omega, show i.1 ≠ d - 1 by omega]
  rw [h0, zero_add]
  simp only [wedgeEmbed_apply, ↓reduceIte, show d - 1 ≠ d - 2 by omega,
    RCLike.inner_apply, conj_trivial, wedgeLastTwo_apply_zero, wedgeLastTwo_apply_one]
@[simp] theorem inner_wedgeEmbed_left {d : ℕ} (hd : 2 ≤ d)
    (v : E₂) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪wedgeEmbed hd v, x⟫_ℝ = ⟪v, wedgeLastTwo hd x⟫_ℝ := by
  rw [real_inner_comm, inner_wedgeEmbed_right, real_inner_comm]

theorem norm_sq_eq_wedgeHead_add_wedgeLastTwo {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ‖wedgeHead hd x‖ ^ 2 + ‖wedgeLastTwo hd x‖ ^ 2 := by
  rw [euclidean_norm_sq, euclidean_norm_sq, euclidean_norm_sq, fin_sum_split_two hd,
    Fin.sum_univ_two]
  simp only [wedgeHead_apply, wedgeLastTwo_apply_zero, wedgeLastTwo_apply_one, add_assoc]

theorem heatKernel_eq_mul_wedgeHead_wedgeLastTwo {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.heatKernel t x =
      TauCeti.heatKernel t (wedgeHead hd x) * TauCeti.heatKernel t (wedgeLastTwo hd x) := by
  have h4pi : 0 < 4 * Real.pi * t := by positivity
  have hd2 : -((d : ℝ)) / 2 = -((d - 2 : ℕ) : ℝ) / 2 + -((2 : ℕ) : ℝ) / 2 := by
    have hcast : ((d - 2 : ℕ) : ℝ) + 2 = (d : ℝ) := by exact_mod_cast (by omega : d - 2 + 2 = d)
    linarith
  rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
    norm_sq_eq_wedgeHead_add_wedgeLastTwo hd x,
    show -(‖wedgeHead hd x‖ ^ 2 + ‖wedgeLastTwo hd x‖ ^ 2) / (4 * t) =
      -‖wedgeHead hd x‖ ^ 2 / (4 * t) + -‖wedgeLastTwo hd x‖ ^ 2 / (4 * t) by ring,
    Real.exp_add, hd2, Real.rpow_add h4pi]; ring

/-- The embedded dihedral root system `{0_{ℝ^{d-2}}} × I_2(m) ⊆ ℝ^d` (`2 ≤ d`). -/
@[expose] noncomputable def wedgeRootSystem (d m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if hd : 2 ≤ d then wedgeEmbed hd '' dihedralRootSystem m else ∅
theorem wedgeRootSystem_def (d m : ℕ) : wedgeRootSystem d m =
    if hd : 2 ≤ d then wedgeEmbed hd '' dihedralRootSystem m else ∅ := rfl
@[simp] theorem wedgeRootSystem_of_two_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    wedgeRootSystem d m = wedgeEmbed hd '' dihedralRootSystem m := by simp [wedgeRootSystem_def, hd]

/-- Canonical separating axis vector `(0, ..., 0, dihedralAxisVec m) ∈ ℝ^d` (`2 ≤ d`). -/
@[expose] noncomputable def wedgeAxisVec (d m : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if hd : 2 ≤ d then wedgeEmbed hd (dihedralAxisVec m) else 0
@[simp] theorem wedgeAxisVec_of_two_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    wedgeAxisVec d m = wedgeEmbed hd (dihedralAxisVec m) := by simp [wedgeAxisVec, hd]

/-- First unit inward facet normal `v_{1,m} ∈ ℝ^d` (`main.tex:1706–1707`). -/
@[expose] noncomputable def wedgeNormal1 (d m : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if hd : 2 ≤ d then wedgeEmbed hd (dihedralSimpleRoot1 m) else 0
@[simp] theorem wedgeNormal1_of_two_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    wedgeNormal1 d m = wedgeEmbed hd (dihedralSimpleRoot1 m) := by simp [wedgeNormal1, hd]

/-- Second unit inward facet normal `v_{2,m} ∈ ℝ^d` (`main.tex:1706–1707`). -/
@[expose] noncomputable def wedgeNormal2 (d m : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if hd : 2 ≤ d then wedgeEmbed hd (dihedralSimpleRoot2 m) else 0
@[simp] theorem wedgeNormal2_of_two_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    wedgeNormal2 d m = wedgeEmbed hd (dihedralSimpleRoot2 m) := by simp [wedgeNormal2, hd]

/-- The wedge open Weyl chamber `H_m = weylChamber (wedgeRootSystem d m) (wedgeAxisVec d m)`. -/
@[expose] noncomputable def wedgeChamber (d m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  weylChamber (wedgeRootSystem d m) (wedgeAxisVec d m)
theorem wedgeChamber_def (d m : ℕ) :
    wedgeChamber d m = weylChamber (wedgeRootSystem d m) (wedgeAxisVec d m) := rfl

private noncomputable def wedgeLift {d : ℕ} (hd : 2 ≤ d) (g : E₂ ≃ₗᵢ[ℝ] E₂) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := wedgeReplace hd x (g (wedgeLastTwo hd x))
  invFun x := wedgeReplace hd x (g.symm (wedgeLastTwo hd x))
  map_add' x y := by
    have hadd : wedgeLastTwo hd (x + y) = wedgeLastTwo hd x + wedgeLastTwo hd y :=
      PiLp.ext fun j ↦ match j with | 0 => rfl | 1 => rfl
    ext i; simp only [wedgeReplace_apply, hadd, map_add, PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    have hsm : wedgeLastTwo hd (c • x) = c • wedgeLastTwo hd x :=
      PiLp.ext fun j ↦ match j with | 0 => rfl | 1 => rfl
    ext i; simp only [wedgeReplace_apply, hsm, map_smul, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]; split_ifs <;> simp
  left_inv x := by simp only [wedgeLastTwo_wedgeReplace, g.symm_apply_apply,
    wedgeReplace_wedgeReplace, wedgeReplace_self]
  right_inv x := by simp only [wedgeLastTwo_wedgeReplace, g.apply_symm_apply,
    wedgeReplace_wedgeReplace, wedgeReplace_self]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖wedgeReplace hd x (g (wedgeLastTwo hd x))‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sq_eq_wedgeHead_add_wedgeLastTwo hd, norm_sq_eq_wedgeHead_add_wedgeLastTwo hd,
      wedgeHead_wedgeReplace, wedgeLastTwo_wedgeReplace, g.norm_map]

private lemma weylReflection_wedgeEmbed {d : ℕ} (hd : 2 ≤ d) (u : E₂) :
    weylReflection (wedgeEmbed hd u) = wedgeLift hd (weylReflection u) := by
  ext x i; change weylReflection (wedgeEmbed hd u) x i =
    wedgeReplace hd x (weylReflection u (wedgeLastTwo hd x)) i
  simp only [weylReflection_apply, inner_wedgeEmbed_left, (wedgeEmbed hd).norm_map,
    wedgeReplace_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, wedgeEmbed_apply]
  split_ifs with h1 h2
  · simp [wedgeLastTwo_apply_zero, show i = ⟨d - 2, by omega⟩ from Fin.ext h1]
  · simp [wedgeLastTwo_apply_one, show i = ⟨d - 1, by omega⟩ from Fin.ext h2]
  · simp

private lemma weylReflection_wedgeEmbed_apply {d : ℕ} (hd : 2 ≤ d) (u v : E₂) :
    weylReflection (wedgeEmbed hd u) (wedgeEmbed hd v) = wedgeEmbed hd (weylReflection u v) := by
  rw [weylReflection_apply, weylReflection_apply, (wedgeEmbed hd).inner_map_map,
    (wedgeEmbed hd).norm_map, map_sub, map_smul]

/-- `wedgeRootSystem d m` is a finite Euclidean root system for all `2 ≤ d` and `1 ≤ m`. -/
theorem isFiniteEuclideanRootSystem_wedgeRootSystem {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    IsFiniteEuclideanRootSystem (wedgeRootSystem d m) := by
  have hR2 := isFiniteEuclideanRootSystem_dihedralRootSystem hm
  rw [wedgeRootSystem_of_two_le hd]
  refine ⟨hR2.finite.image (wedgeEmbed hd), ?_, ?_, ?_⟩
  · rintro ⟨a, ha, ha0⟩
    exact hR2.zero_notMem ((by simpa using congr_arg (wedgeLastTwo hd) ha0 : a = 0) ▸ ha)
  · rintro α ⟨a, ha, rfl⟩; ext β
    simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe, Submodule.mem_span_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨⟨b, hb, rfl⟩, c, hc⟩
      have hca : c • a = b := (wedgeEmbed hd).injective (by simpa [map_smul] using hc)
      rcases hR2.eq_or_eq_neg_of_smul_mem ha (hca ▸ hb) with h1 | h2
      exacts [Or.inl (by rw [← hc, ← map_smul, h1]),
        Or.inr (by rw [← hc, ← map_smul, h2, map_neg])]
    · rcases h with rfl | rfl
      exacts [⟨⟨a, ha, rfl⟩, 1, one_smul ℝ _⟩,
        ⟨⟨-a, hR2.neg_mem ha, map_neg _ _⟩, -1, neg_one_smul ℝ _⟩]
  · rintro α ⟨a, ha, rfl⟩; ext β; simp only [Set.mem_image]
    refine ⟨fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨weylReflection a b, hR2.weylReflection_mem ha hb,
        h ▸ (weylReflection_wedgeEmbed_apply hd a b).symm⟩,
      fun ⟨b, hb, h⟩ ↦ ⟨wedgeEmbed hd (weylReflection a b),
        ⟨weylReflection a b, hR2.weylReflection_mem ha hb, rfl⟩,
        by rw [weylReflection_wedgeEmbed_apply, weylReflection_weylReflection, h]⟩⟩

theorem wedgeAxisVec_notMem_weylWallUnion {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    wedgeAxisVec d m ∉ weylWallUnion (wedgeRootSystem d m) := by
  rw [mem_weylWallUnion_iff, wedgeRootSystem_of_two_le hd, wedgeAxisVec_of_two_le hd]
  rintro ⟨_, ⟨u, hu, rfl⟩, h0⟩; rw [(wedgeEmbed hd).inner_map_map] at h0
  exact dihedralAxisVec_notMem_weylWallUnion hm (mem_weylWallUnion_iff.mpr ⟨u, hu, h0⟩)

private lemma dSR1_eq (m : ℕ) : dihedralSimpleRoot1 m =
    if m = 1 then WithLp.toLp 2 ![1, 0] else if Even m then WithLp.toLp 2 ![0, 1]
    else WithLp.toLp 2
      ![Real.sin (Real.pi / (2 * (m : ℝ))), Real.cos (Real.pi / (2 * (m : ℝ)))] := rfl
private lemma dSR2_eq (m : ℕ) : dihedralSimpleRoot2 m =
    if Even m then WithLp.toLp 2 ![Real.sin (Real.pi / (m : ℝ)), -Real.cos (Real.pi / (m : ℝ))]
    else WithLp.toLp 2
      ![Real.sin (Real.pi / (2 * (m : ℝ))), -Real.cos (Real.pi / (2 * (m : ℝ)))] := rfl

/-- Unit norm of `wedgeNormal1 d m` and `wedgeNormal2 d m` (`2 ≤ d`, `2 ≤ m`). -/
theorem norm_wedgeNormals {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    ‖wedgeNormal1 d m‖ = 1 ∧ ‖wedgeNormal2 d m‖ = 1 := by
  have hmne : m ≠ 1 := by omega
  rw [wedgeNormal1_of_two_le hd, wedgeNormal2_of_two_le hd, (wedgeEmbed hd).norm_map,
    (wedgeEmbed hd).norm_map, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  by_cases he : Even m <;>
    simp [dSR1_eq, dSR2_eq, hmne, he, Real.sin_sq_add_cos_sq]

/-- Angle inner product `⟪v_{1,m}, v_{2,m}⟫ = -cos(π/m)` (`main.tex:1709`, `2 ≤ d`, `2 ≤ m`). -/
theorem inner_wedgeNormal1_wedgeNormal2 {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    ⟪wedgeNormal1 d m, wedgeNormal2 d m⟫_ℝ = -Real.cos (Real.pi / (m : ℝ)) := by
  rw [wedgeNormal1_of_two_le hd, wedgeNormal2_of_two_le hd, (wedgeEmbed hd).inner_map_map,
    PiLp.inner_apply, Fin.sum_univ_two]
  have hmne : m ≠ 1 := by omega
  by_cases he : Even m
  · simp [dSR1_eq, dSR2_eq, hmne, he]
  · simp only [dSR1_eq, dSR2_eq, hmne, he, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    rw [show Real.pi / (m : ℝ) = 2 * (Real.pi / (2 * (m : ℝ))) by ring, Real.cos_two_mul']; ring

/-- Wedge chamber characterization: `x ∈ H_m ↔ x'' ∈ dihedralChamber m`. -/
theorem mem_wedgeChamber_iff {d m : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ wedgeChamber d m ↔ wedgeLastTwo hd x ∈ dihedralChamber m := by
  simp only [wedgeChamber_def, dihedralChamber_def, mem_weylChamber_iff, mem_posRoots_iff,
    wedgeRootSystem_of_two_le hd, wedgeAxisVec_of_two_le hd]
  refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ ?_⟩
  · simpa only [inner_wedgeEmbed_right] using h (wedgeEmbed hd α)
      ⟨⟨α, hα.1, rfl⟩, by simpa only [(wedgeEmbed hd).inner_map_map] using hα.2⟩
  · rcases hα with ⟨⟨α, hαR, rfl⟩, hpos⟩
    rw [(wedgeEmbed hd).inner_map_map] at hpos; rw [inner_wedgeEmbed_right]; exact h α ⟨hαR, hpos⟩

/-- Half-space characterization `H_m = {x | ⟪x, v_{1,m}⟫ > 0} ∩ {x | ⟪x, v_{2,m}⟫ > 0}`. -/
theorem wedgeChamber_eq_halfSpace_inter {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    wedgeChamber d m =
      {x | 0 < ⟪x, wedgeNormal1 d m⟫_ℝ} ∩ {x | 0 < ⟪x, wedgeNormal2 d m⟫_ℝ} := by
  have hm1 : 1 ≤ m := by omega
  ext x
  rw [mem_wedgeChamber_iff hd, dihedralChamber_def,
    mem_weylChamber_iff_weylSimpleRoots (isFiniteEuclideanRootSystem_dihedralRootSystem hm1)
      (dihedralAxisVec_notMem_weylWallUnion hm1),
    weylSimpleRoots_dihedralRootSystem_of_two_le hm]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Set.mem_inter_iff, Set.mem_ofPred_eq, wedgeNormal1_of_two_le hd, wedgeNormal2_of_two_le hd,
    inner_wedgeEmbed_right]

/-- Closure characterization: `x ∈ closure (wedgeChamber d m) ↔ x'' ∈ closure (dihedralChamber m)`.
-/
theorem mem_closure_wedgeChamber_iff {d m : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ closure (wedgeChamber d m) ↔ wedgeLastTwo hd x ∈ closure (dihedralChamber m) := by
  simp only [wedgeChamber_def, dihedralChamber_def, closure_weylChamber_eq, Set.mem_ofPred_eq,
    mem_posRoots_iff, wedgeRootSystem_of_two_le hd, wedgeAxisVec_of_two_le hd]
  refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ ?_⟩
  · simpa only [inner_wedgeEmbed_right] using h (wedgeEmbed hd α)
      ⟨⟨α, hα.1, rfl⟩, by simpa only [(wedgeEmbed hd).inner_map_map] using hα.2⟩
  · rcases hα with ⟨⟨α, hαR, rfl⟩, hpos⟩
    rw [(wedgeEmbed hd).inner_map_map] at hpos; rw [inner_wedgeEmbed_right]; exact h α ⟨hαR, hpos⟩

/-- First flat boundary face `S_{1,m}` of `H_m` (`main.tex:1718–1719`). -/
@[expose] noncomputable def wedgeFace1 (d m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if _ : 2 ≤ d then {x | wedgeLastTwo ‹_› x ∈ dihedralBoundaryRay1 m} else ∅
@[simp] theorem mem_wedgeFace1_iff {d m : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ wedgeFace1 d m ↔ wedgeLastTwo hd x ∈ dihedralBoundaryRay1 m := by simp [wedgeFace1, hd]

/-- Second flat boundary face `S_{2,m}` of `H_m` (`main.tex:1718–1719`). -/
@[expose] noncomputable def wedgeFace2 (d m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if _ : 2 ≤ d then {x | wedgeLastTwo ‹_› x ∈ dihedralBoundaryRay2 m} else ∅
@[simp] theorem mem_wedgeFace2_iff {d m : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ wedgeFace2 d m ↔ wedgeLastTwo hd x ∈ dihedralBoundaryRay2 m := by simp [wedgeFace2, hd]

/-- The edge `E_m = ℝ^{d-2} × {0}` of `H_m` (`main.tex:1720`). -/
@[expose] noncomputable def wedgeEdge (d _m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if _ : 2 ≤ d then {x | wedgeLastTwo ‹_› x = 0} else ∅
@[simp] theorem mem_wedgeEdge_iff {d m : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ wedgeEdge d m ↔ wedgeLastTwo hd x = 0 := by simp [wedgeEdge, hd]

private lemma mem_ray_iff_orth {v : E₂} {α : ℝ} :
    v ∈ {z : E₂ | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec α} ↔
      0 ≤ v 0 * Real.cos α + v 1 * Real.sin α ∧
        v 0 * Real.sin α - v 1 * Real.cos α = 0 := by
  refine ⟨fun ⟨s, hs, hvs⟩ ↦ ?_, fun ⟨hproj, horth⟩ ↦ ⟨v 0 * Real.cos α + v 1 * Real.sin α,
      hproj, ?_⟩⟩
  · subst hvs; refine ⟨?_, by simp; ring⟩
    simp only [PiLp.smul_apply, smul_eq_mul, planarUnitVec_apply_zero, planarUnitVec_apply_one]
    have hid : s * Real.cos α * Real.cos α + s * Real.sin α * Real.sin α = s := by
      linear_combination s * Real.cos_sq_add_sin_sq α
    linarith
  · ext i; fin_cases i
    · change v 0 = (v 0 * Real.cos α + v 1 * Real.sin α) * Real.cos α
      linear_combination -v 0 * Real.cos_sq_add_sin_sq α + Real.sin α * horth
    · change v 1 = (v 0 * Real.cos α + v 1 * Real.sin α) * Real.sin α
      linear_combination -v 1 * Real.cos_sq_add_sin_sq α - Real.cos α * horth

private lemma mem_dihedralBoundaryRay_iff_closure_and_inner {m : ℕ} (hm : 2 ≤ m) (v : E₂) :
    (v ∈ dihedralBoundaryRay1 m ↔ v ∈ closure (dihedralChamber m) ∧
      ⟪v, if Even m then dihedralSimpleRoot1 m else dihedralSimpleRoot2 m⟫_ℝ = 0) ∧
    (v ∈ dihedralBoundaryRay2 m ↔ v ∈ closure (dihedralChamber m) ∧
      ⟪v, if Even m then dihedralSimpleRoot2 m else dihedralSimpleRoot1 m⟫_ℝ = 0) := by
  have hm1 : 1 ≤ m := by omega
  have hmne : m ≠ 1 := by omega
  have hcl : v ∈ closure (dihedralChamber m) ↔
      0 ≤ ⟪v, dihedralSimpleRoot1 m⟫_ℝ ∧ 0 ≤ ⟪v, dihedralSimpleRoot2 m⟫_ℝ := by
    rw [dihedralChamber_def, mem_closure_weylChamber_iff_weylSimpleRoots
      (isFiniteEuclideanRootSystem_dihedralRootSystem hm1)
      (dihedralAxisVec_notMem_weylWallUnion hm1), weylSimpleRoots_dihedralRootSystem_of_two_le hm]
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  have hinner : ∀ u : E₂, ⟪v, u⟫_ℝ = v 0 * u 0 + v 1 * u 1 := fun u ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
  by_cases he : Even m
  · let s := Real.sin (Real.pi / m); let c := Real.cos (Real.pi / m)
    have hsin : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < m)))
    simp only [he, ↓reduceIte, dihedralBoundaryRay1_def, dihedralBoundaryRay2_def, hcl, hinner,
      dSR1_eq, dSR2_eq, hmne, mem_ray_iff_orth, Real.cos_zero,
      Real.sin_zero, mul_one, mul_zero, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> (constructor <;> rintro ⟨h1, h2⟩)
    · have hv1 : v 1 = 0 := by linarith
      exact ⟨⟨by linarith, by rw [hv1, zero_mul, add_zero]; exact mul_nonneg h1 hsin.le⟩, hv1⟩
    · have hv1 : v 1 = 0 := by linarith
      rw [hv1, zero_mul, add_zero] at h1
      exact ⟨nonneg_of_mul_nonneg_left h1.2 hsin, by linarith⟩
    · have heq : v 1 = (v 0 * c + v 1 * s) * s - (v 0 * s - v 1 * c) * c := by
        linear_combination -v 1 * Real.cos_sq_add_sin_sq (Real.pi / m)
      rw [h2, zero_mul, sub_zero] at heq
      exact ⟨⟨heq ▸ mul_nonneg h1 hsin.le, by linarith⟩, by linarith⟩
    · have heq : (v 0 * c + v 1 * s) * s = v 1 := by
        linear_combination v 1 * Real.cos_sq_add_sin_sq (Real.pi / m) +
          c * (by linarith : v 0 * s - v 1 * c = 0)
      exact ⟨nonneg_of_mul_nonneg_left (by linarith [h1.1]) hsin, by linarith⟩
  · have hodd := Nat.not_even_iff_odd.mp he
    have hm3 : 3 ≤ m := by obtain ⟨r, rfl⟩ := hodd; omega
    let ψ := Real.pi / (2 * (m : ℝ)); let s := Real.sin ψ; let c := Real.cos ψ
    have hsin : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < 2 * m)))
    have hcos : 0 < c := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) < ψ by positivity],
       by dsimp [ψ]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
          exact_mod_cast (by omega : 2 < 2 * m)⟩
    simp only [he, ↓reduceIte, dihedralBoundaryRay1_def, dihedralBoundaryRay2_def, hcl, hinner,
      dSR1_eq, dSR2_eq, hmne, mem_ray_iff_orth, Real.sin_neg, Real.cos_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> (constructor <;> rintro ⟨h1, h2⟩)
    · have heq : v 1 = (v 0 * c + v 1 * s) * s - (v 0 * s - v 1 * c) * c := by
        linear_combination -v 1 * Real.cos_sq_add_sin_sq ψ
      rw [h2, zero_mul, sub_zero] at heq
      have hv1 : 0 ≤ v 1 := heq ▸ mul_nonneg h1 hsin.le
      exact ⟨⟨by linarith [mul_nonneg hv1 hcos.le], by linarith⟩, by linarith⟩
    · have hv0 : 0 ≤ v 0 := nonneg_of_mul_nonneg_left (by linarith [h1.1, h2]) hsin
      have hv1 : 0 ≤ v 1 := nonneg_of_mul_nonneg_left (by linarith [h1.1, h2]) hcos
      exact ⟨add_nonneg (mul_nonneg hv0 hcos.le) (mul_nonneg hv1 hsin.le), by linarith⟩
    · have heq : -v 1 = (v 0 * c + v 1 * -s) * s + (v 0 * -s - v 1 * c) * c := by
        linear_combination v 1 * Real.cos_sq_add_sin_sq ψ
      rw [h2, zero_mul, add_zero] at heq
      have hv1 : 0 ≤ -v 1 := heq ▸ mul_nonneg h1 hsin.le
      exact ⟨⟨by linarith, by linarith [mul_nonneg hv1 hcos.le]⟩, by linarith⟩
    · have hv0 : 0 ≤ v 0 := nonneg_of_mul_nonneg_left (by linarith [h1.2, h2]) hsin
      have hv1 : 0 ≤ -v 1 := nonneg_of_mul_nonneg_left (by linarith [h1.2, h2]) hcos
      exact ⟨by linarith [mul_nonneg hv0 hcos.le, mul_nonneg hv1 hsin.le], by linarith⟩

/-- `wedgeFace1 d m` equals the corresponding `weylFacet` of `wedgeChamber d m`. -/
theorem wedgeFace1_eq_weylFacet {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    wedgeFace1 d m = weylFacet (wedgeRootSystem d m) (wedgeAxisVec d m)
      (if Even m then wedgeNormal1 d m else wedgeNormal2 d m) := by
  ext x; rw [mem_wedgeFace1_iff hd, mem_weylFacet_iff, ← wedgeChamber_def,
    mem_closure_wedgeChamber_iff hd, (mem_dihedralBoundaryRay_iff_closure_and_inner hm _).1]
  by_cases he : Even m <;> simp [he, wedgeNormal1_of_two_le hd, wedgeNormal2_of_two_le hd]

/-- `wedgeFace2 d m` equals the corresponding `weylFacet` of `wedgeChamber d m`. -/
theorem wedgeFace2_eq_weylFacet {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    wedgeFace2 d m = weylFacet (wedgeRootSystem d m) (wedgeAxisVec d m)
      (if Even m then wedgeNormal2 d m else wedgeNormal1 d m) := by
  ext x; rw [mem_wedgeFace2_iff hd, mem_weylFacet_iff, ← wedgeChamber_def,
    mem_closure_wedgeChamber_iff hd, (mem_dihedralBoundaryRay_iff_closure_and_inner hm _).2]
  by_cases he : Even m <;> simp [he, wedgeNormal1_of_two_le hd, wedgeNormal2_of_two_le hd]

/-- Edge characterization `E_m = S_{1,m} ∩ S_{2,m}` (`main.tex:1720`). -/
theorem wedgeEdge_eq_inter {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    wedgeEdge d m = wedgeFace1 d m ∩ wedgeFace2 d m := by
  ext x; simp only [mem_wedgeEdge_iff hd, Set.mem_inter_iff, mem_wedgeFace1_iff hd,
    mem_wedgeFace2_iff hd, mem_dihedralBoundaryRay1_iff, mem_dihedralBoundaryRay2_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · by_cases he : Even m <;> simp only [he, ↓reduceIte] <;>
      exact ⟨⟨0, le_rfl, by simp [hx]⟩, ⟨0, le_rfl, by simp [hx]⟩⟩
  · by_cases he : Even m <;> simp only [he, ↓reduceIte] at h1 h2
    · obtain ⟨_, _, hs⟩ := h1; obtain ⟨t, _, ht⟩ := h2
      have h1_coord := congr_arg (fun z : E₂ ↦ z 1) (hs.symm.trans ht)
      simp only [PiLp.smul_apply, smul_eq_mul, planarUnitVec_apply_one, Real.sin_zero,
        mul_zero] at h1_coord
      have hsin : Real.sin (Real.pi / (m : ℝ)) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
        (by positivity) (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < m)))).ne'
      rw [ht, (mul_eq_zero.mp h1_coord.symm).resolve_right hsin, zero_smul]
    · obtain ⟨s, hs0, hs⟩ := h1; obtain ⟨t, ht0, ht⟩ := h2
      have h1_coord := congr_arg (fun z : E₂ ↦ z 1) (hs.symm.trans ht)
      simp only [PiLp.smul_apply, smul_eq_mul, planarUnitVec_apply_one, Real.sin_neg] at h1_coord
      have hsin : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) := Real.sin_pos_of_pos_of_lt_pi
        (by positivity) (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < 2 * m)))
      rw [hs, (by nlinarith : s = 0), zero_smul]

private lemma infDist_wedgeLiftSet {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    {S₂ : Set E₂} (hne : S₂.Nonempty) :
    Metric.infDist x {y | wedgeLastTwo hd y ∈ S₂} = Metric.infDist (wedgeLastTwo hd x) S₂ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | wedgeLastTwo hd y ∈ S₂}
  have hSne : S.Nonempty := let ⟨z₀, hz₀⟩ := hne; ⟨wedgeEmbed hd z₀, by simpa [S] using hz₀⟩
  apply le_antisymm
  · refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
    let y := wedgeReplace hd x z
    have hdist : dist x y = dist (wedgeLastTwo hd x) z :=
      (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <| by
        rw [dist_eq_norm, dist_eq_norm, norm_sq_eq_wedgeHead_add_wedgeLastTwo hd (x - y),
          wedgeHead_sub, wedgeHead_wedgeReplace, sub_self, norm_zero, zero_pow two_ne_zero,
          zero_add, wedgeLastTwo_sub, wedgeLastTwo_wedgeReplace]
    exact hdist ▸ Metric.infDist_le_dist_of_mem (by simp [y, wedgeLastTwo_wedgeReplace, hz])
  · refine (Metric.le_infDist hSne).mpr fun y hy ↦ ?_
    have hle : dist (wedgeLastTwo hd x) (wedgeLastTwo hd y) ≤ dist x y :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mp <| by
        rw [dist_eq_norm, dist_eq_norm, norm_sq_eq_wedgeHead_add_wedgeLastTwo hd (x - y),
          wedgeLastTwo_sub]
        exact le_add_of_nonneg_left (sq_nonneg _)
    exact (Metric.infDist_le_dist_of_mem (show wedgeLastTwo hd y ∈ S₂ from hy)).trans hle

/-- Exact distance identity `δ_{S_{1,m}}(x) = δ_{L_{1,m}}(x'')` (`main.tex:1722`). -/
theorem infDist_wedgeFace1 {d m : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (wedgeFace1 d m) =
      Metric.infDist (wedgeLastTwo hd x) (dihedralBoundaryRay1 m) := by
  have hne : (dihedralBoundaryRay1 m).Nonempty := ⟨0, by
    rw [mem_dihedralBoundaryRay1_iff]; split_ifs <;> exact ⟨0, le_rfl, (zero_smul ℝ _).symm⟩⟩
  simpa only [wedgeFace1, hd, ↓reduceDIte] using infDist_wedgeLiftSet hd x hne

/-- Exact distance identity `δ_{S_{2,m}}(x) = δ_{L_{2,m}}(x'')` (`main.tex:1722`). -/
theorem infDist_wedgeFace2 {d m : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (wedgeFace2 d m) =
      Metric.infDist (wedgeLastTwo hd x) (dihedralBoundaryRay2 m) := by
  have hne : (dihedralBoundaryRay2 m).Nonempty := ⟨0, by
    rw [mem_dihedralBoundaryRay2_iff]; split_ifs <;> exact ⟨0, le_rfl, (zero_smul ℝ _).symm⟩⟩
  simpa only [wedgeFace2, hd, ↓reduceDIte] using infDist_wedgeLiftSet hd x hne

/-- Exact distance identity `δ_{E_m}(x) = ‖x''‖` (`main.tex:1722`). -/
theorem infDist_wedgeEdge {d m : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (wedgeEdge d m) = ‖wedgeLastTwo hd x‖ := by
  have hset : wedgeEdge d m = {y | wedgeLastTwo hd y ∈ ({0} : Set E₂)} := by
    ext y; simp [wedgeEdge, hd]
  rw [hset, infDist_wedgeLiftSet hd x (Set.singleton_nonempty 0), infDist_origin_eq_norm]

end WedgeGeometry

/-! ### Heat-kernel factorization and conditional `\eqref{hip222}` -/

section WedgeHeatKernel

private noncomputable def wedgeLiftHom {d : ℕ} (hd : 2 ≤ d) :
    (E₂ ≃ₗᵢ[ℝ] E₂) →* (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) where
  toFun := wedgeLift hd
  map_one' := by
    ext x i; change wedgeReplace hd x (wedgeLastTwo hd x) i = x i; rw [wedgeReplace_self]
  map_mul' g h := by
    ext x i
    change wedgeReplace hd x (g (h (wedgeLastTwo hd x))) i = wedgeReplace hd
      (wedgeReplace hd x (h (wedgeLastTwo hd x)))
      (g (wedgeLastTwo hd (wedgeReplace hd x (h (wedgeLastTwo hd x))))) i
    rw [wedgeLastTwo_wedgeReplace, wedgeReplace_wedgeReplace]

private lemma wedgeLiftHom_injective {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (wedgeLiftHom hd) := fun g h hgh ↦ by
  ext v j; have := congr_arg (fun f ↦ wedgeLastTwo hd (f (wedgeEmbed hd v)) j) hgh
  simpa [wedgeLiftHom, wedgeLift, wedgeLastTwo_wedgeReplace] using this

private lemma wedgeGroup_eq_map {d m : ℕ} (hd : 2 ≤ d) :
    weylGroup (wedgeRootSystem d m) = (weylGroup (dihedralRootSystem m)).map (wedgeLiftHom hd) := by
  rw [weylGroup_def, weylGroup_def, MonoidHom.map_closure, wedgeRootSystem_of_two_le hd]
  congr 1; ext f; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨u, hu, hfu⟩ ↦ ⟨u, hu, hfu ▸ (weylReflection_wedgeEmbed hd u).symm⟩,
    fun ⟨u, hu, hfu⟩ ↦ ⟨u, hu, hfu ▸ weylReflection_wedgeEmbed hd u⟩⟩

private noncomputable def wedgeGroupEquiv {d m : ℕ} (hd : 2 ≤ d) :
    weylGroup (dihedralRootSystem m) ≃* weylGroup (wedgeRootSystem d m) :=
  let toW : weylGroup (dihedralRootSystem m) → weylGroup (wedgeRootSystem d m) := fun g ↦
    ⟨wedgeLiftHom hd g.1, by rw [wedgeGroup_eq_map hd]; exact Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩
  { toEquiv := Equiv.ofBijective toW
      ⟨fun _ _ h ↦ Subtype.ext (wedgeLiftHom_injective hd (congr_arg Subtype.val h)),
       fun g ↦ by
         have hg : g.1 ∈ (weylGroup (dihedralRootSystem m)).map (wedgeLiftHom hd) := by
           rw [← wedgeGroup_eq_map hd]; exact g.2
         rcases Subgroup.mem_map.mp hg with ⟨h, hh, hgh⟩
         exact ⟨⟨h, hh⟩, Subtype.ext hgh⟩⟩
    map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul (wedgeLiftHom hd) g₁.1 g₂.1) }

private lemma weylSignDet_wedgeGroupEquiv {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (g : weylGroup (dihedralRootSystem m)) :
    weylSignDet (wedgeRootSystem d m) (wedgeGroupEquiv hd g) =
      weylSignDet (dihedralRootSystem m) g := by
  have hRd := isFiniteEuclideanRootSystem_dihedralRootSystem hm
  have hRw := isFiniteEuclideanRootSystem_wedgeRootSystem hd hm
  let φ : weylGroup (dihedralRootSystem m) →* ℤˣ :=
    (weylSignDet (wedgeRootSystem d m)).comp (wedgeGroupEquiv hd).toMonoidHom
  suffices h : ∀ s (hs : s ∈ weylGroup (dihedralRootSystem m)),
      φ ⟨s, hs⟩ = weylSignDet (dihedralRootSystem m) ⟨s, hs⟩ from h g.1 g.2
  intro s hs
  have hs' : s ∈ Subgroup.closure (weylReflection '' dihedralRootSystem m) :=
    (weylGroup_def (dihedralRootSystem m)).symm ▸ hs
  induction hs' using Subgroup.closure_induction with
  | mem s hs_img =>
    rcases hs_img with ⟨u, hu, rfl⟩
    have huw : wedgeEmbed hd u ∈ wedgeRootSystem d m :=
      (wedgeRootSystem_of_two_le hd m).symm ▸ ⟨u, hu, rfl⟩
    have hsw : wedgeGroupEquiv hd ⟨weylReflection u, Subgroup.subset_closure ⟨u, hu, rfl⟩⟩ =
        ⟨weylReflection (wedgeEmbed hd u), weylReflection_mem_weylGroup huw⟩ :=
      Subtype.ext (weylReflection_wedgeEmbed hd u).symm
    change weylSignDet (wedgeRootSystem d m)
      (wedgeGroupEquiv hd ⟨weylReflection u, Subgroup.subset_closure ⟨u, hu, rfl⟩⟩) = _
    rw [hsw, weylSignDet_weylReflection hRw huw, weylSignDet_weylReflection hRd hu]
  | one => change φ 1 = weylSignDet (dihedralRootSystem m) 1; simp [map_one]
  | mul x y hx hy ihx ihy =>
    have hx' := (weylGroup_def (dihedralRootSystem m)).symm ▸ hx
    have hy' := (weylGroup_def (dihedralRootSystem m)).symm ▸ hy
    change φ (⟨x, hx'⟩ * ⟨y, hy'⟩) = weylSignDet (dihedralRootSystem m) (⟨x, hx'⟩ * ⟨y, hy'⟩)
    rw [map_mul, map_mul, ihx hx', ihy hy']
  | inv x hx ih =>
    have hx' := (weylGroup_def (dihedralRootSystem m)).symm ▸ hx
    change φ (⟨x, hx'⟩⁻¹) = weylSignDet (dihedralRootSystem m) (⟨x, hx'⟩⁻¹)
    rw [map_inv, map_inv, ih hx']

/-- Product factorization of the Dirichlet heat kernel on the wedge `H_m` (`main.tex:1714`). -/
theorem weylEtaHeatKernel_wedge_eq_mul_dihedral {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    weylEtaHeatKernel (wedgeRootSystem d m) (weylSignDet (wedgeRootSystem d m)) t x y =
      TauCeti.heatKernel t (wedgeHead hd x - wedgeHead hd y) *
        weylEtaHeatKernel (dihedralRootSystem m) (weylSignDet (dihedralRootSystem m)) t
          (wedgeLastTwo hd x) (wedgeLastTwo hd y) := by
  rw [weylEtaHeatKernel_def, weylEtaHeatKernel_def, ← (wedgeGroupEquiv hd).toEquiv.tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun g ↦ ?_
  have hk : TauCeti.heatKernel t ((wedgeGroupEquiv hd g).1 x - y) =
      TauCeti.heatKernel t (wedgeHead hd x - wedgeHead hd y) *
        TauCeti.heatKernel t (g.1 (wedgeLastTwo hd x) - wedgeLastTwo hd y) := by
    change TauCeti.heatKernel t (wedgeLift hd g.1 x - y) = _
    rw [heatKernel_eq_mul_wedgeHead_wedgeLastTwo hd ht, wedgeHead_sub, wedgeLastTwo_sub]
    dsimp [wedgeLift]; rw [wedgeHead_wedgeReplace, wedgeLastTwo_wedgeReplace]
  change ((weylSignDet (wedgeRootSystem d m) (wedgeGroupEquiv hd g) : ℤ) : ℝ) *
      TauCeti.heatKernel t ((wedgeGroupEquiv hd g).1 x - y) = _
  rw [weylSignDet_wedgeGroupEquiv hd hm g, hk]; ring

/-- Right-hand side profile of `\eqref{hip222}` on `H_m × H_m × (0, ∞)` (`main.tex:1725`). -/
@[expose] noncomputable def wedgeBoundRHS (d m : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (min 1 (Metric.infDist x (wedgeEdge d m) * Metric.infDist y (wedgeEdge d m) / t)) ^ (m - 2) *
    min 1 (Metric.infDist x (wedgeFace1 d m) * Metric.infDist y (wedgeFace1 d m) / t) *
    min 1 (Metric.infDist x (wedgeFace2 d m) * Metric.infDist y (wedgeFace2 d m) / t) *
    TauCeti.heatKernel t (x - y)

/-- Conditional `\eqref{hip222}` for all `3 ≤ d`, `2 ≤ m` assuming
`DihedralChamberHeatKernelConjectureFor m`. -/
theorem wedge_heatKernel_comparable_of_conjecture {d m : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m)
    (hconj : DihedralChamberHeatKernelConjectureFor m) :
    IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ wedgeChamber d m ∧ p.2.1 ∈ wedgeChamber d m ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (wedgeRootSystem d m) (weylSignDet (wedgeRootSystem d m))
        p.2.2 p.1 p.2.1)
      (fun p ↦ wedgeBoundRHS d m p.2.2 p.1 p.2.1) := by
  have hd2 : 2 ≤ d := by omega
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p | p.1 ∈ wedgeChamber d m ∧ p.2.1 ∈ wedgeChamber d m ∧ 0 < p.2.2}
  have hpull := ((dihedralChamberHeatKernelConjectureFor_iff_dist hm).mp hconj).comp_mapsTo
    (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      (wedgeLastTwo hd2 p.1, wedgeLastTwo hd2 p.2.1, p.2.2))
    (T := S) fun p hp ↦ ⟨(mem_wedgeChamber_iff hd2 p.1).mp hp.1,
      (mem_wedgeChamber_iff hd2 p.2.1).mp hp.2.1, hp.2.2⟩
  have hhead : IsUniformlyComparableOn S
      (fun p ↦ TauCeti.heatKernel p.2.2 (wedgeHead hd2 p.1 - wedgeHead hd2 p.2.1))
      (fun p ↦ TauCeti.heatKernel p.2.2 (wedgeHead hd2 p.1 - wedgeHead hd2 p.2.1)) :=
    IsUniformlyComparableOn.refl fun p hp ↦ TauCeti.heatKernel_pos hp.2.2 _
  refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun p hp ↦ ?_)).mp (hhead.mul hpull)
  · dsimp only; exact (weylEtaHeatKernel_wedge_eq_mul_dihedral hd2 (by omega) hp.2.2 p.1 p.2.1).symm
  · dsimp only
    rw [wedgeBoundRHS, ← infDist_wedgeEdge hd2 (m := m) p.1, ← infDist_wedgeEdge hd2 (m := m) p.2.1,
      ← infDist_wedgeFace1 hd2 p.1, ← infDist_wedgeFace1 hd2 p.2.1,
      ← infDist_wedgeFace2 hd2 p.1, ← infDist_wedgeFace2 hd2 p.2.1,
      ← wedgeHead_sub hd2, ← wedgeLastTwo_sub hd2,
      mul_comm (TauCeti.heatKernel p.2.2 (wedgeHead hd2 (p.1 - p.2.1))), mul_assoc,
      mul_comm (TauCeti.heatKernel p.2.2 (wedgeLastTwo hd2 (p.1 - p.2.1))),
      ← heatKernel_eq_mul_wedgeHead_wedgeLastTwo hd2 hp.2.2 (p.1 - p.2.1)]

end WedgeHeatKernel

/-! ### Erratum 5: Counterexamples for printed `R = R_1 ⊔ R_{2,m}` and line 1726 -/

section ErratumFive

/-- Printed `R_1 = {±e_1, ..., ±e_{d-2}, 0, 0}` (`main.tex:1697`). -/
@[expose] noncomputable def printedWedgeR1 (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ i : Fin (d - 2),
    v = EuclideanSpace.single ⟨i.1, by omega⟩ (1 : ℝ) ∨
      v = -EuclideanSpace.single ⟨i.1, by omega⟩ (1 : ℝ)} ∪ {0}
/-- Printed `R_{2,m}` using `2d` and `2πj/m` with independent `±` signs (`main.tex:1698–1699`). -/
@[expose] noncomputable def printedWedgeR2 (d m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if hd : 2 ≤ d then
    {v | ∃ j < 2 * d, ∃ s₁ ∈ ({1, -1} : Set ℝ), ∃ s₂ ∈ ({1, -1} : Set ℝ),
      v = wedgeEmbed hd (WithLp.toLp 2
        ![s₁ * Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ)),
          s₂ * Real.sin (2 * Real.pi * (j : ℝ) / (m : ℝ))])}
  else ∅
/-- Printed union `R_1 ∪ R_{2,m}` (`main.tex:1696–1699`). -/
@[expose] noncomputable def printedWedgeR (d m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  printedWedgeR1 d ∪ printedWedgeR2 d m
/-- Erratum 5 (`main.tex:1697`): `0 ∈ printedWedgeR1 d` for all `d`. -/
theorem zero_mem_printedWedgeR1 (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ printedWedgeR1 d := Or.inr rfl
theorem not_isFiniteEuclideanRootSystem_printedWedgeR1 (d : ℕ) :
    ¬ IsFiniteEuclideanRootSystem (printedWedgeR1 d) :=
  fun hR ↦ hR.zero_notMem (zero_mem_printedWedgeR1 d)
theorem not_isFiniteEuclideanRootSystem_printedWedgeR (d m : ℕ) :
    ¬ IsFiniteEuclideanRootSystem (printedWedgeR d m) :=
  fun hR ↦ hR.zero_notMem (Or.inl (zero_mem_printedWedgeR1 d))
/-- Erratum 5 (`d = 3, m = 4`): `e_0 ∈ printedWedgeR 3 4` while `e_0 ∉ wedgeRootSystem 3 4`. -/
theorem printedWedgeR_ne_wedgeRootSystem_d3_m4 : printedWedgeR 3 4 ≠ wedgeRootSystem 3 4 := by
  intro heq
  have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ printedWedgeR 3 4 :=
    Or.inl (Or.inl ⟨0, Or.inl rfl⟩)
  rw [heq, wedgeRootSystem_of_two_le (by decide : 2 ≤ 3)] at hmem
  rcases hmem with ⟨v, _, hv⟩
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hv; simp at h0

/-- Printed duplicate-face RHS from `main.tex:1726` (`δ_{S_{1,m}}` used twice). -/
@[expose] noncomputable def printedWedgeDuplicateRHS (d m : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (min 1 (Metric.infDist x (wedgeEdge d m) * Metric.infDist y (wedgeEdge d m) / t)) ^ (m - 2) *
    (min 1 (Metric.infDist x (wedgeFace1 d m) * Metric.infDist y (wedgeFace1 d m) / t)) ^ 2 *
    TauCeti.heatKernel t (x - y)

private lemma exists_dihedral_ray_family {m : ℕ} (hm : 2 ≤ m) :
    ∃ c₀ ε₀ : ℝ, 0 < c₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ v ∈ dihedralChamber m, 1 ≤ ‖v‖ ∧
        Metric.infDist v (dihedralBoundaryRay1 m) = ε ∧
        c₀ ≤ Metric.infDist v (dihedralBoundaryRay2 m) := by
  by_cases he : Even m
  · let s := Real.sin (Real.pi / (m : ℝ)); let c := Real.cos (Real.pi / (m : ℝ))
    have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < m)))
    refine ⟨s / 2, min (1 / 2) (s / 2), half_pos hs, lt_min (by norm_num) (half_pos hs),
      min_le_left _ _, fun ε ⟨hε, hε_hi⟩ ↦ ?_⟩
    have hε_s : ε ≤ s / 2 := hε_hi.le.trans (min_le_right _ _)
    let v : E₂ := WithLp.toLp 2 ![1, ε]
    have hv : v ∈ dihedralChamber m := (mem_dihedralChamber_even_iff hm he).mpr
      ⟨hε, by change 0 < 1 * s - ε * c; nlinarith [Real.cos_le_one (Real.pi / m)]⟩
    refine ⟨v, hv, (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp <| by
        rw [euclidean_norm_sq, Fin.sum_univ_two]; change 1 ^ 2 ≤ 1 ^ 2 + ε ^ 2
        nlinarith [sq_nonneg ε], by rw [infDist_dihedralBoundaryRay1_even hm he hv]; rfl, ?_⟩
    rw [infDist_dihedralBoundaryRay2_even hm he hv]
    change s / 2 ≤ 1 * s - ε * c; nlinarith [Real.cos_le_one (Real.pi / m)]
  · have hodd := Nat.not_even_iff_odd.mp he
    have hm3 : 3 ≤ m := by obtain ⟨r, rfl⟩ := hodd; omega
    let ψ := Real.pi / (2 * (m : ℝ)); let s := Real.sin ψ; let c := Real.cos ψ
    have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < 2 * m)))
    have hc : 0 < c := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) < ψ by positivity],
        by dsimp [ψ]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
           exact_mod_cast (by omega : 2 < 2 * m)⟩
    refine ⟨s * c, min (1 / 2) (s * c), mul_pos hs hc, lt_min (by norm_num) (mul_pos hs hc),
      min_le_left _ _, fun ε ⟨hε, hε_hi⟩ ↦ ?_⟩
    have hε_sc : ε ≤ s * c := hε_hi.le.trans (min_le_right _ _)
    let v : E₂ := WithLp.toLp 2 ![c + ε * s, s - ε * c]
    have hsub : v 0 * s - v 1 * c = ε := by
      change (c + ε * s) * s - (s - ε * c) * c = ε; linear_combination ε * Real.sin_sq_add_cos_sq ψ
    have hadd : s * c ≤ v 0 * s + v 1 * c := by
      change s * c ≤ (c + ε * s) * s + (s - ε * c) * c
      nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg s, sq_nonneg c]
    have hv : v ∈ dihedralChamber m := by
      rw [mem_dihedralChamber_odd_iff hm3 hodd]; change |v 1| * c < v 0 * s
      rw [show |v 1| * c < v 0 * s ↔ -(v 0 * s) < v 1 * c ∧ v 1 * c < v 0 * s by
        rw [← abs_of_pos hc, ← abs_mul, abs_lt, abs_of_pos hc]]
      exact ⟨by linarith [mul_pos hs hc], by linarith⟩
    refine ⟨v, hv, (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp <| by
        rw [euclidean_norm_sq, Fin.sum_univ_two]; change 1 ^ 2 ≤ (c + ε * s) ^ 2 + (s - ε * c) ^ 2
        have hid : (c + ε * s) ^ 2 + (s - ε * c) ^ 2 = (c ^ 2 + s ^ 2) * (1 + ε ^ 2) := by ring
        rw [hid, Real.cos_sq_add_sin_sq]; nlinarith [sq_nonneg ε],
      by rwa [infDist_dihedralBoundaryRay1_odd hm3 hodd hv],
      by rwa [infDist_dihedralBoundaryRay2_odd hm3 hodd hv]⟩

/-- Erratum 5 (`main.tex:1726`): for every `d ≥ 3` and `m ≥ 2`, the true `\eqref{hip222}` RHS
`wedgeBoundRHS d m` is NOT uniformly comparable to the printed duplicate `δ_{S_{1,m}}` RHS. -/
theorem not_wedgeBoundRHS_comparable_printed {d m : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) :
    ¬ IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ wedgeChamber d m ∧ p.2.1 ∈ wedgeChamber d m ∧ 0 < p.2.2}
      (fun p ↦ wedgeBoundRHS d m p.2.2 p.1 p.2.1)
      (fun p ↦ printedWedgeDuplicateRHS d m p.2.2 p.1 p.2.1) := by
  rintro ⟨C, hC, hcomp⟩; have hd2 : 2 ≤ d := by omega
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨c₀, ε₀, hc₀, hε₀, hε₀_le, hfam⟩ := exists_dihedral_ray_family hm
  let K := min 1 (c₀ ^ 2); have hK : 0 < K := lt_min zero_lt_one (sq_pos_of_pos hc₀)
  let ε := min (ε₀ / 2) (Real.sqrt (K / (2 * C)))
  have hε : 0 < ε := lt_min (half_pos hε₀) (Real.sqrt_pos.mpr (div_pos hK (by positivity)))
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  obtain ⟨v, hv, hnv, hδ₁, hδ₂⟩ := hfam ε ⟨hε, hε_lt⟩
  let x := wedgeEmbed hd2 v
  have hx : x ∈ wedgeChamber d m := (mem_wedgeChamber_iff hd2 x).mpr (by simpa [x] using hv)
  obtain ⟨_, _, hhi⟩ := hcomp (x, x, 1) ⟨hx, hx, zero_lt_one⟩; dsimp only [x] at hhi
  rw [wedgeBoundRHS, printedWedgeDuplicateRHS, infDist_wedgeEdge hd2,
    infDist_wedgeFace1 hd2, infDist_wedgeFace2 hd2] at hhi
  simp only [wedgeLastTwo_wedgeEmbed, div_one, sub_self, hδ₁] at hhi
  have hε1 : ε ≤ 1 := hε_lt.le.trans (hε₀_le.trans (by norm_num))
  rw [min_eq_left (by nlinarith : 1 ≤ ‖v‖ * ‖v‖), min_eq_right (by nlinarith : ε * ε ≤ 1),
    one_pow, one_mul, one_mul, ← mul_assoc] at hhi
  have hcancel :=
    le_of_mul_le_mul_right hhi (TauCeti.heatKernel_pos zero_lt_one (0 : EuclideanSpace ℝ (Fin d)))
  have hle_K : K ≤ min 1 (Metric.infDist v (dihedralBoundaryRay2 m) *
      Metric.infDist v (dihedralBoundaryRay2 m)) := le_min (min_le_left _ _)
    ((min_le_right _ _).trans (by rw [← sq]; exact pow_le_pow_left₀ hc₀.le hδ₂ 2))
  have hcancel2 : K ≤ C * ε ^ 2 := by
    rw [show ε * ε = ε ^ 2 by ring] at hcancel
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_left hle_K (sq_nonneg ε)).trans (hcancel.trans_eq (by ring)))
      (sq_pos_of_pos hε)
  have hε_sq : ε ^ 2 ≤ K / (2 * C) := (pow_le_pow_left₀ hε.le (min_le_right _ _) 2).trans_eq
    (Real.sq_sqrt (div_pos hK (by positivity)).le)
  have hC_lt : C * ε ^ 2 < K := (mul_le_mul_of_nonneg_left hε_sq hC0.le).trans_lt
    (by field_simp [hC0.ne']; linarith)
  linarith

end ErratumFive

end Papers.arxiv_2401_03957
